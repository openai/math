module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Defs

/-!
# Exact pullbacks in sheets
-/

@[expose] public section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet

variable {C : Sheet}

/-- Pullback square, with directions

```
    f    h
   ↗      ↘
  •        •
   ↘      ↗
    g    k
```

We mean a pullback in the abelian envelope, i.e. exact also on elements. -/
structure IsPullback (f g h k : C.Arr) : Prop where
  left : f.src = g.src
  right : h.tgt = k.tgt
  top : f.tgt = h.src
  bot : g.tgt = k.src
  mono : (f.pair g).Mono
  exact : Exact (f.pair g) ((-h).copair k)

end OAI.NumberTheory.BSD.RADCOM.Sheet
