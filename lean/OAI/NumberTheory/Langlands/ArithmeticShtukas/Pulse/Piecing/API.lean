module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.PieceAPI
public import OAI.NumberTheory.Langlands.Screen
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.SkyGood
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Physical
public import OAI.NumberTheory.Langlands.Valid

/-! Interface for the covector observation step of pulse installation. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open ArithmeticIntersections Meters

class Piecing : Prop where
  piece {B : Base} [B.Valid] {N : Sky finiteKit B.R} [N.Good] {T}
    (M : Sky.Screen B N (Physical.script T)) {w}
    (h : M.Valid Set.univ Physical.rate w) (E : GField) (e : ∃ n, E = T.K n) :
    PieceAPI B N E T (fun _ ω => Physical.model (M.eval ω)) w

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
