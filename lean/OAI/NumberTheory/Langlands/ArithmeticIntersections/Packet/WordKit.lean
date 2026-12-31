module

public import OAI.NumberTheory.Langlands.PPHom
public import OAI.NumberTheory.Langlands.RawPP.Height
public import OAI.NumberTheory.Langlands.PacketArray
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Word

/-!
# Word kits

P1 stabilization:rank, in normalized units. Divide rank and height on each word
by its ambient rank (before taking arrays). Passive extension = full-wire extension.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open scoped ENNReal

/-- A normalized array system on every tensor word. -/
structure WordKit where
  sys : Word → UnitPP ℝ
  cyl {X Y : Word} : X.Ar Y → (sys X).Hom (sys Y)
  cyl_refl {X a} (p : (sys X).pred a) : cyl X.refl p = p
  cyl_seq {X Y Z : Word} (f : X.Ar Y) (g : Y.Ar Z) {a} (p : (sys X).pred a) :
    cyl (f.seq g) p = cyl g (cyl f p)
  len_cyl {X Y : Word} (f : X.Ar Y) {a} (p : (sys X).pred a) :
    (sys Y).len (cyl f p) = (sys X).len p
  len_rect {X Y a b} (p : (sys X).pred a) (q : (sys Y).pred b) :
    (sys (X.pair Y)).len ((sys (X.pair Y)).rect
      (cyl (X.inl Y) p) (cyl (X.inr Y) q)) = (sys X).len p * (sys Y).len q

attribute [simp] WordKit.cyl_refl WordKit.len_cyl WordKit.len_rect

namespace WordKit

variable (K : WordKit)


/-- Normalized heights nonincreasing under extension, with tensor inequalities. -/
structure Height where
  atWord : ∀ X, (K.sys X).Height
  cyl_le {X Y : Word} (f : X.Ar Y) {a} (p : (K.sys X).pred a) :
    atWord Y (K.cyl f p) ≤ atWord X p
  rect_le {X Y a b} (p : (K.sys X).pred a) (q : (K.sys Y).pred b) :
    atWord (X.pair Y) ((K.sys (X.pair Y)).rect
      (K.cyl (X.inl Y) p) (K.cyl (X.inr Y) q)) ≤
      ENNReal.ofReal ((K.sys X).len p) * atWord Y q +
        ENNReal.ofReal ((K.sys Y).len q) * atWord X p
  corect_le {X Y a b} (p : (K.sys X).pred a) (q : (K.sys Y).pred b) :
    atWord (X.pair Y) ((K.sys (X.pair Y)).corect
      (K.cyl (X.inl Y) p) (K.cyl (X.inr Y) q)) ≤
      ENNReal.ofReal ((K.sys X).len (⊤ : (K.sys X).pred a) - (K.sys X).len p) * atWord Y q +
        ENNReal.ofReal ((K.sys Y).len (⊤ : (K.sys Y).pred b) - (K.sys Y).len q) * atWord X p

instance : CoeFun K.Height (fun _ => ∀ X, (K.sys X).Height) :=
  ⟨Height.atWord⟩

end WordKit

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
