import OAI.Geometry.Skein.LeePhase.RelativePhase

/-!
Explicit Gaussian coefficients certify the chain map and relative phase identities for
elementary tangle moves.
-/

namespace OAI.Geometry.Skein.LeePhase.Tables.CommuteCrossings

private def baseEntries : List DottedEntry :=
 [⟨[false, false],[false, false], [0, 1, 2, 3],[false, false, false, false], 0⟩,
 ⟨[false, true],[true, false], [0, 1, 2, 10],[false, false, false, false], 0⟩,
 ⟨[true, false],[false, true], [0, 2, 3, 4],[false, false, false, false], 0⟩,
 ⟨[true, true],[true, true], [0, 2, 4, 10],[false, false, false, false], 2⟩]

def entries (p q : Bit) : List DottedEntry :=
 match p, q with
 | false, false => baseEntries
 | false, true => baseEntries
 | true, false => baseEntries
 | true, true => baseEntries

def degree : ℤ := 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in

theorem valid (p q : Bit) : ValidTable (commuteCrossings p q) (entries p q) degree := by
 cases p <;> cases q <;> decide +kernel

end OAI.Geometry.Skein.LeePhase.Tables.CommuteCrossings

namespace OAI.Geometry.Skein.LeePhase.Tables.CapKink

private def baseEntries : List DottedEntry :=
 [⟨[true, false],[false], [0, 2],[false, true], 0⟩,
 ⟨[true, false],[false], [0, 2],[true, false], 2⟩]

def entries (p : Bit) : List DottedEntry :=
 match p with
 | false => baseEntries
 | true => baseEntries

def degree : ℤ := 1

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in

theorem valid (p : Bit) : ValidTable (capKink p) (entries p) degree := by
 cases p <;> decide +kernel

end OAI.Geometry.Skein.LeePhase.Tables.CapKink

namespace OAI.Geometry.Skein.LeePhase.Tables.CupKink

private def baseEntries : List DottedEntry :=
 [⟨[false, true],[false], [0, 2],[false, true], 1⟩,
 ⟨[false, true],[false], [0, 2],[true, false], 3⟩]

def entries (p : Bit) : List DottedEntry :=
 match p with
 | false => baseEntries
 | true => baseEntries

def degree : ℤ := 1

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in

theorem valid (p : Bit) : ValidTable (cupKink p) (entries p) degree := by
 cases p <;> decide +kernel

end OAI.Geometry.Skein.LeePhase.Tables.CupKink

namespace OAI.Geometry.Skein.LeePhase.Tables.SlideCap

private def baseEntries : List DottedEntry :=
 [⟨[false],[false, true, false], [0, 2],[false, false], 3⟩,
 ⟨[false],[true, false, false], [0, 8],[false, false], 3⟩]

private def alternateEntries : List DottedEntry :=
 [⟨[false],[false, true, false], [0, 1],[false, false], 3⟩,
 ⟨[false],[true, false, false], [0, 7],[false, false], 3⟩]

def entries (p q : Bit) : List DottedEntry :=
 match p, q with
 | false, false => baseEntries
 | false, true => alternateEntries
 | true, false => baseEntries
 | true, true => alternateEntries

def degree : ℤ := -1

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in

theorem valid (p q : Bit) : ValidTable (slideCap p q) (entries p q) degree := by
 cases p <;> cases q <;> decide +kernel

end OAI.Geometry.Skein.LeePhase.Tables.SlideCap

namespace OAI.Geometry.Skein.LeePhase.Tables.SlideCup

private def baseEntries : List DottedEntry :=
 [⟨[false, false, true],[false], [0, 1],[false, false], 3⟩,
 ⟨[false, true, false],[false], [0, 5],[false, false], 1⟩]

private def alternateEntries : List DottedEntry :=
 [⟨[false, false, true],[false], [0, 2],[false, false], 3⟩,
 ⟨[false, true, false],[false], [0, 4],[false, false], 1⟩]

def entries (p q : Bit) : List DottedEntry :=
 match p, q with
 | false, false => baseEntries
 | false, true => alternateEntries
 | true, false => baseEntries
 | true, true => alternateEntries

def degree : ℤ := 1

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in

theorem valid (p q : Bit) : ValidTable (slideCup p q) (entries p q) degree := by
 cases p <;> cases q <;> decide +kernel

end OAI.Geometry.Skein.LeePhase.Tables.SlideCup

namespace OAI.Geometry.Skein.LeePhase.Tables.BraidRelation

private def baseEntries : List DottedEntry :=
 [⟨[false, false, false],[false, false, false], [0, 1, 2],[false, false, false], 0⟩,
 ⟨[false, false, true],[false, true, false], [0, 2, 9],[false, false, false], 0⟩,
 ⟨[false, true, false],[false, false, true], [0, 1, 7],[false, false, false], 0⟩,
 ⟨[false, true, false],[true, false, false], [0, 1, 7],[false, false, false], 0⟩,
 ⟨[false, true, true],[true, false, true], [0, 1, 16],[false, false, false], 0⟩,
 ⟨[false, true, true],[true, true, false], [0, 1, 9],[false, false, false], 0⟩,
 ⟨[true, false, true],[false, true, true], [0, 2, 3],[false, false, false], 2⟩,
 ⟨[true, false, true],[true, false, true], [0, 3, 16],[false, false, false], 2⟩,
 ⟨[true, true, false],[false, true, true], [0, 2, 7],[false, false, false], 0⟩,
 ⟨[true, true, false],[true, false, true], [0, 7, 16],[false, false, false], 0⟩]

def entries (p : Bit) : List DottedEntry :=
 match p with
 | false => baseEntries
 | true => baseEntries

def degree : ℤ := 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in

theorem valid (p : Bit) : ValidTable (braidRelation p) (entries p) degree := by
 cases p <;> decide +kernel

end OAI.Geometry.Skein.LeePhase.Tables.BraidRelation

namespace OAI.Geometry.Skein.LeePhase.Tables.InverseCrossings

private def baseEntries : List DottedEntry :=
 [⟨[false, true],[], [0, 1],[false, false], 0⟩,
 ⟨[true, false],[], [0, 2],[false, false], 2⟩]

private def alternateEntries : List DottedEntry :=
 [⟨[false, true],[], [0, 2],[false, false], 3⟩,
 ⟨[true, false],[], [0, 1],[false, false], 1⟩]

def entries (p q : Bit) : List DottedEntry :=
 match p, q with
 | false, false => baseEntries
 | false, true => alternateEntries
 | true, false => baseEntries
 | true, true => alternateEntries

def degree : ℤ := 1

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in

theorem valid (p q : Bit) : ValidTable (inverseCrossings p q) (entries p q) degree := by
 cases p <;> cases q <;> decide +kernel

end OAI.Geometry.Skein.LeePhase.Tables.InverseCrossings

namespace OAI.Geometry.Skein.LeePhase.Tables.CommuteCap

private def baseEntries : List DottedEntry :=
 [⟨[false, false],[false, false], [0, 2, 3],[false, false, false], 0⟩,
 ⟨[true, false],[false, true], [0, 2, 6],[false, false, false], 0⟩]

private def alternateEntries : List DottedEntry :=
 [⟨[false, false],[false, false], [0, 1, 2],[false, false, false], 0⟩,
 ⟨[true, false],[false, true], [0, 2, 4],[false, false, false], 0⟩]

def entries (p q i : Bit) : List DottedEntry :=
 match p, q, i with
 | false, false, false => baseEntries
 | false, false, true => alternateEntries
 | false, true, false => baseEntries
 | false, true, true => alternateEntries
 | true, false, false => baseEntries
 | true, false, true => alternateEntries
 | true, true, false => baseEntries
 | true, true, true => alternateEntries

def degree : ℤ := 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in

theorem valid (p q i : Bit) : ValidTable (commuteCap p q i) (entries p q i) degree := by
 cases p <;> cases q <;> cases i <;> decide +kernel

end OAI.Geometry.Skein.LeePhase.Tables.CommuteCap

namespace OAI.Geometry.Skein.LeePhase.Tables.CommuteCup

private def baseEntries : List DottedEntry :=
 [⟨[false, false],[false, false], [0, 1, 2],[false, false, false], 0⟩,
 ⟨[false, true],[true, false], [0, 2, 8],[false, false, false], 0⟩]

private def alternateEntries : List DottedEntry :=
 [⟨[false, false],[false, false], [0, 1, 4],[false, false, false], 0⟩,
 ⟨[false, true],[true, false], [0, 4, 6],[false, false, false], 0⟩]

def entries (p q i : Bit) : List DottedEntry :=
 match p, q, i with
 | false, false, false => baseEntries
 | false, false, true => alternateEntries
 | false, true, false => baseEntries
 | false, true, true => alternateEntries
 | true, false, false => baseEntries
 | true, false, true => alternateEntries
 | true, true, false => baseEntries
 | true, true, true => alternateEntries

def degree : ℤ := 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 400000 in

theorem valid (p q i : Bit) : ValidTable (commuteCup p q i) (entries p q i) degree := by
 cases p <;> cases q <;> cases i <;> decide +kernel

end OAI.Geometry.Skein.LeePhase.Tables.CommuteCup
