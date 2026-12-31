module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Snapshot
public import OAI.NumberTheory.Langlands.BF.RackBring

/-!
# Comparison with images

In addition to `SnapshotAPI`, on the LMS of local formal bundles we
have a floored-image operation. Results:

* preservation of positivity by moving images;
* weak subharmonicity with the bill on a single charged input;
* image ticket rule (hence weighted comparisons as well).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

open CategoryTheory.Langlands

open BLine BF Set

universe u
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
  [SemTensor C] [TailTensor C] [LMS.CompletionTheory.{u}] {A B : Row (FB C)}

namespace Theater

variable (T : Theater K (FB.system C))

/-- Eligible moving arrow. Uniform cost bound needed here;
for applications to WPSH with only local uniform bounds, use locality. -/
abbrev Plays (f : K → Wire A B) :=
  Player (pt ⁻¹' T.U) (fun _ => {x | Jensen.MarkOn _ T.U (T.gens T.U) x}) f

variable [IsAlgClosed K]

structure Repertoire : Prop where
  /-- Tensor with a passive wire on the right (the other side can be
  built using composition with fixed braiding arrows). -/
  pad {A B : Row (FB C)} {f : K → Wire A B} (D : Row (FB C)) :
    T.Plays f → T.Plays (fun z => BF.pad (f z) D)
  pos {A B : Row (FB C)} {f : K → Wire A B} {u v} :
    T.Plays f → T.Pos u → T.Pos v →
      T.Pos (fun z => bring (f z) (u z) (v z))
  bill {A : Row (FB C)} {u : K → FB.system C A} {m} :
    T.Charge u m → WPSHOn T.U m
  passive {A B : Row (FB C)} {u : K → FB.system C A} {m} (w : FB.system C B) :
    T.Charge u m → T.Charge (fun z => (FB.system C).mul (u z) w) m
  /-- Single charged comparison. Units probability, hence the dimension ratio. -/
  charged {A B : Row (FB C)} {f : K → Wire A B} {u v m} :
    T.Plays f → T.Charge u m → T.Pos v →
    WPSHOn T.U (fun z => rk (bring (f z) (u z) (v z)) + A.dim / B.dim * m z)
  image {A B : Row (FB C)} {f : K → Wire A B}
      {W x μ r s e h p q u v m n} :
    T.Plays f → bring (f x) r s = s →
    T.TicketOn W x μ r e p u m →
    T.TicketOn W x μ s h q v n →
    T.TicketOn W x μ s (bring (f x) e h) (A.dim / B.dim * p + q)
      (fun z => bring (f z) (u z) (v z)) (fun z => A.dim / B.dim * m z + n z)

end Theater

class ImageAPI : Prop where
  repertoire {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
    [IsAlgClosed K] [CompleteSpace K]
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
    [SemTensor C] [TailTensor C] [LMS.CompletionTheory.{0}]
    {T : Theater K (FB.system C)} :
    T.Valid → T.Repertoire

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel
