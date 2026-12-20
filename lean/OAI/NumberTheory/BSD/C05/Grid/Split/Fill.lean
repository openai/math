module

public import OAI.NumberTheory.BSD.C05.Grid.Split.Spec
public import OAI.NumberTheory.BSD.C05.Grid.Abel.API
public import OAI.NumberTheory.BSD.C05.Grid.Propagate.Target
public import OAI.NumberTheory.BSD.C05.Grid.Sect.API

import OAI.NumberTheory.BSD.C05.Grid.Split.Families

/-!
# Splitting
-/

namespace OAI.NumberTheory.BSD.C05

public theorem canSplit
    [SectionAPI] [GridMassAPI] [SplitCompatible] : CanSplit where
  grid hd s _ hp V := hd.freezeProps s hp V
  good s _ _ hd := hd.splitProps s
  bare k _ _ _ hY _ hd := hd.bare k hY
  family _ -- k
      _ _ _ -- mass, padding, family
      _ _ _ _ _ _ -- axes
      _ _ _ -- split, pairings
      hd _ hp V := hd.condition hp V

end OAI.NumberTheory.BSD.C05
