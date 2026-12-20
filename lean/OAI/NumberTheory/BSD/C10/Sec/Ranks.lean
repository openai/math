module

public import OAI.NumberTheory.BSD.C10.Sec.Coherent
public import OAI.NumberTheory.BSD.C10.Sec.Matrix
public import OAI.NumberTheory.BSD.C09.Spread.Defs

public section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10.Engine

open ShaFiniteness Stage Obj HeckeWeil.AR

/-- Rank laws in the limit category. -/
class Ranks (e : Engine) : Prop where
  sec_vol (c : Cfg) :
    (e.sec c).lim.vol = e.N.mixedV c.bg c.mat

  ker_ord {c d : Cfg} {p : Pack palette}
      (f : Face c d p) (x : Exit p) (v : p.Vert)
      (hv : ∀ w, w = v) (ha : IsEmpty p.aux.ix) :
    len (e.exit f x).lim.ker =
      e.N.mixedV d.bg (d.mat - .spike (.inl (f.rest.vert v)) ((x.ord v).len / (e.a : ℝ)))

  ker_aux {c d : Cfg} {p : Pack palette}
      (f : Face c d p) (x : Exit p) (j : p.aux.ix)
      (hj : ∀ k, k = j) (hv : IsEmpty p.Vert) :
    ∃ s ∈ Set.Icc (0:ℝ) 1, len (e.exit f x).lim.ker ≤
      e.N.exitBound d.bg d.mat (.inr (f.rest.aux.emb j)) (x.aux j) s

export Ranks (sec_vol ker_ord ker_aux)

class Good (e : Engine) : Prop extends e.Coherent, e.Ranks

end OAI.NumberTheory.BSD.C10.Engine
