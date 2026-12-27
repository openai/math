module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Gear.Scene.Simulation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.PMor.Absorb

/-!
# Delayed transfers

Anchored transfers are unique up to homotopy with delay at least ten.
We assume the source sample splits. Anchors themselves are self-
transfers, homotopy projectors. The predicates are designed to be
automatically preserved under simulation; we get the triangle
composition law **in larger contexts**. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits
open BSD.P3.Stars BSD.SharedCat

namespace BSD.P6.Gear.Scene

variable {I G : Type} [LinearOrder I] [Group G]
  {u v : Aster I G → Prop} {d d' : Base I G}
  {C D : Type*} [Category* C] [Category* D]
  [Preadditive C] [Preadditive D]
  [FDel C] [FDel D] [HasFastSums C] [HasFastSums D]
  {X : Subtype u ⥤ C} (s : Scene d X) {k : ℤ}
  {A B A' : Sample u} {K L M : CochainComplex C ℤ}
  (a : Gear X A K) (b : Gear X B L)

structure Anchor (p : PMor k K K) : Prop where
  loc : s.Local a a p
  stays : s.Stays a a p
  delayed : p.Delayed 10
  idem : PMor.DelEq 10 (p.comp p) p

structure Transfer (p : PMor k K K) (f : PMor k K L) : Prop where
  anchor : s.Anchor a p
  fits : s.Fits a b f
  delayed : f.Delayed 10
  absorb : PMor.DelEq 10 (p.comp f) f


variable {s a b} {c : Gear X A' M}
  {p : PMor k K K} {f f' : PMor k K L}

lemma Anchor.self (hp : s.Anchor a p) : s.Transfer a a p p :=
  ⟨hp,hp.loc.intertwines,hp.delayed,hp.idem⟩

theorem Transfer.unique (hf : s.Transfer a b p f) (hf' : s.Transfer a b p f')
    (ha : s.Split k A) :
    PMor.DelEq 10 f f' :=
  PMor.absorb_compare hf.anchor.delayed (by norm_num) hf.absorb hf'.absorb
    (hf.anchor.stays.agree ha hf.fits hf'.fits) a.finite_support

lemma exists_anchor_power
    (hl : s.Local a a p) (hs : s.Stays a a p) (hd : p.Delayed 10) :
    ∃ n > 0, s.Anchor a (p.iter n) := by
  have h := hs.fixed hl
  obtain ⟨n,pos,d,e⟩ := PMor.powering hd (by norm_num) h a.finite_support 10
  have he := (s.arrow_inj a a).mpr (PMor.class_iter p h pos)
  exact ⟨n,pos, by rwa [Local, he], by rwa [Stays,he], d, e⟩

section

variable [IsCodirectedOrder (Sample d.Valid)]

theorem Transfer.post (hf : s.Transfer a b p f) {g : PMor k L M}
    (hg : s.Fits b c g) (dg : g.Delayed 0) :
    s.Transfer a c p (f.comp g) where
  anchor := hf.anchor
  fits := hf.fits.comp hg
  delayed := by simpa using hf.delayed.comp dg
  absorb := by simpa [PMor.comp_assoc] using hf.absorb.post dg


lemma Anchor.post (hp : s.Anchor a p)
    (hf : s.Fits a b f) (df : f.Delayed 0) :
    s.Transfer a b p (p.comp f) :=
  hp.self.post hf df

lemma Transfer.comp (hf : s.Transfer a b p f) {g : PMor k L M} {q : PMor k L L}
    (hg : s.Transfer b c q g) :
    s.Transfer a c p (f.comp g) :=
  hf.post hg.fits (hg.delayed.mono (by norm_num))

theorem Transfer.triangle (hf : s.Transfer a b p f)
    {g : PMor k L M} {q : PMor k L L} {h : PMor k K M}
    (hg : s.Transfer b c q g) (hh : s.Transfer a c p h)
    (ha : s.Split k A) :
    PMor.DelEq 10 (f.comp g) h :=
  (hf.comp hg).unique hh ha

lemma Transfer.compare_res [HasFiniteBiproducts C] (hf : s.Transfer a b p f)
    {h : PMor k K M} (hh : s.Transfer a c p h)
    (v : B ⟶ A') (hv : (PMor.ofHom k (b.res c v)).Delayed 0)
    (ha : s.Split k A) :
    PMor.DelEq 10 (f.comp (PMor.ofHom k (b.res c v))) h :=
  (hf.post ((s.local_res b c v).intertwines) hv).unique hh ha

end

section

variable {Y : Subtype v ⥤ D} (t : Scene d' Y)
  {h : u ≤ v} {F : C ⥤ D} [F.Additive] [PreservesDel F]
  (w : Move h F X Y)


lemma Anchor.map (e : Enlarge d d') (hp : s.Anchor a p) :
    t.Anchor (w.push a) (p.map F) where
  loc := hp.loc.map t w e
  stays := hp.stays.map t w e
  delayed := hp.delayed.map F
  idem := by simpa using hp.idem.map F

lemma Transfer.map (e : Enlarge d d') (hf : s.Transfer a b p f) :
    t.Transfer (w.push a) (w.push b) (p.map F) (f.map F) where
  anchor := hf.anchor.map t w e
  fits := hf.fits.map t w e
  delayed := hf.delayed.map F
  absorb := by simpa using hf.absorb.map F

end

end BSD.P6.Gear.Scene

end OAI.NumberTheory.BirchSwinnertonDyer
