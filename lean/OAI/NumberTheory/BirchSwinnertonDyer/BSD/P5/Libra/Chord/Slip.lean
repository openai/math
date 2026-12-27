module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Legging

/-!
# Restricting pages to leg coordinates

On a bead the `bill` takes the hi page to leg D by restriction. It reads the
stage quotient, but landing in the *whole* leg (not just modulo the preceding
lo); moreover we may thicken the leg, even when filtering in [0,1]. This matters
when carrying a thickness-two equation back to a single-layer reading on Y.

The pocket here is called the slip; cf. Rect `cuff`, specialized to a bead but
with thickness τ independent of the object.
This development is in `OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Legging` (re-exported here).

-/
