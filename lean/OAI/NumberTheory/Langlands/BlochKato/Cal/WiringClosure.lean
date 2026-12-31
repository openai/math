module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Hearing

import OAI.NumberTheory.Langlands.BlochKato.Cal.Audible
import OAI.Probability.Langlands.Cov.ResponseClosure
import OAI.NumberTheory.Langlands.BlochKato.Cal.Compression

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal

open Probability.Langlands

theorem Compression.proved : Compression := by
  let := Cov.responseTheorems
  exact compression

theorem Hearing.proved : Hearing := by
  exact hearing

end OAI.NumberTheory.Langlands.BlochKato.Cal
