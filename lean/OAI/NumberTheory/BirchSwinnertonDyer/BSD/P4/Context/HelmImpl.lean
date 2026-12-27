module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.HelmSpec
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PrismSmooth

/-! # Provider bridge -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory BSD.Bound



noncomputable def Context.realHelm (C : Context) : Helm C where
  clock hx A q := (hx.asPrim A q).prism
  junk hx A q _ hs := (hx.asPrim A q).prism_junk hs
  support hx A q := (hx.asPrim A q).prism_supported
  strict hx A q _ hp s _ := (hx.asPrim A q).prism_strict hp s
  beta hx A q s _ := (hx.prism_spray A q s).symm
  ferry hx hy h A q r k _ hs := ((hx.asPrim A q).prism_switch (hy.asPrim A r)
    (.primary h.star h.base k A) hs (hx.wet_passage hy h (.inl k))).symm
  coeff hx A B f q _ hs := (hx.prism_coeff (A:=A) (B:=B) f.hom q hs
    ((hx.coeff f).wet q)).symm
  prune g A q _ hs := ((g.src.asPrim A q).prism_remove (g.tgt.asPrim A q)
    (g.tag _).toFits hs ((g.prune A).wet q)).symm
  undo hx hy _ h A q := (hx.asPrim A q).unclip (hy.asPrim A q) (h.retag _)
  undo_src hx hy _ h A q := (hx.asPrim A q).trim_unclip (hy.asPrim A q) (h.retag _)
  undo_tgt hx hy _ h A q := (hx.asPrim A q).unclip_trim (hy.asPrim A q) (h.retag _)
  undo_strict hx hy _ h A q _ hp := (hx.asPrim A q).unclip_strict (hy.asPrim A q)
    (h.retag _) hp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
