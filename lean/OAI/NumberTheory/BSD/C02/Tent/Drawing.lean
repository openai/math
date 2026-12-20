module
public import OAI.NumberTheory.BSD.C02.Charge.Run
public import OAI.NumberTheory.BSD.C02.Entropy.Request
public import OAI.NumberTheory.BSD.C02.LA.Portfolio
public import OAI.NumberTheory.BSD.C02.Tent.Bud

set_option autoImplicit false

public section
namespace OAI.NumberTheory.BSD.C02.Tent

class Drawing [Timbre] : Prop where
  bud_exists {K : NF} {s : Scale} (T : Target K s) :
    ∃ b : Bud T, b.Displays (fun C => C.run)
  staff_ray {K : NF} (v : K.Pl) (s : Scale) (A : HeckeWeil.Ent.Reg s.ent) :
    Note.Ray s (Note.staff v.1 (letter A) 1) A.rate
  X_ray {K : NF} {s : Scale} {T : Target K s} {b : Bud T}
      (hb : b.Displays (fun C => C.run)) {N : Modulus} {v : K.Pl}
      (h : Bud.Room T N v) :
    Note.Ray s (b.X N v) T.mass
  sketch {K : NF} (s : Scale) (a : ∀ v : K.Pl, Tower v) (v : K.Pl) :
    ∃ k : Sketch v.1 s (diorama s a v),
      ∀ {T : Target K s} {b : Bud T}, b.Displays (fun C => C.run) →
      ∀ {N}, Bud.Room T N v →
      ∀ {t}, 0 < t → ∀ {i y f}, T.Test a N v t i y f →
        ∃ c ∈ k.reps y, ((b.X N v).dilate t).Emits f c

end OAI.NumberTheory.BSD.C02.Tent
