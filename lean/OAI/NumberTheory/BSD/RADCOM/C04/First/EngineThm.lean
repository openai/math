module
public import OAI.NumberTheory.BSD.RADCOM.C04.First.Engine

namespace OAI.NumberTheory.BSD.RADCOM.C04.Engine

universe u v

/-- Maximal rank engine. -/
public class EngineThm : Prop where
  full {V : Type v} {Color : Type} [Fintype Color] [Nonempty Color]
    {L : Type u} [SemilatticeSup L] [OrderBot L]
    {pl : Places V Color}
    {ρ w : ℝ} {len : L → ℝ} {packet : Box → Color → L}
    (hw : Windows pl) (hp : Paid pl ρ w len packet) :
    Full ρ w len packet

end OAI.NumberTheory.BSD.RADCOM.C04.Engine
